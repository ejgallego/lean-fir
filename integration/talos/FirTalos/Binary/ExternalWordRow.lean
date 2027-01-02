module

public import Fir.Compiler.PrimitiveTable
public import FirTalos.Binary.ExternalReplies

/-!
# Source types of unary and binary word primitives

These rows record the concrete scalar tags on the two sides of a leaf
operation. Reading a scalar of the input tag must always succeed, and
giving a result must produce the indicated scalar directly.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler.Primitives

def Reads (α : Type) [Leaf α] (tag : ScalarType) : Prop :=
  ∀ v : Spec.ScalarValue .bits32, v.type = tag → ∃ x : α, Leaf.read (.scalar v) = some x

def Gives (α : Type) [Leaf α] (tag : ScalarType) : Prop :=
  ∀ x : α, ∃ v : Spec.ScalarValue .bits32, Leaf.give x = .scalar v ∧ v.type = tag

inductive WordRow (n : Name) : List ScalarType → ScalarType → Prop where
  | unary {α β : Type} [Leaf α] [Leaf β] {a b : ScalarType}
      (f : α → β) (table : leafTable n = some (fn1 f))
      (arg : Reads α a) (result : Gives β b) : WordRow n [a] b
  | binary {α β γ : Type} [Leaf α] [Leaf β] [Leaf γ] {a b c : ScalarType}
      (f : α → β → γ) (table : leafTable n = some (fn2 f))
      (left : Reads α a) (right : Reads β b) (result : Gives γ c) : WordRow n [a, b] c

end FirTalos.Binary.ExternalWords
