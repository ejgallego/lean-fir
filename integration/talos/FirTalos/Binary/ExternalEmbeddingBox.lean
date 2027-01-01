module

public import FirTalos.Binary.ExternalEmbeddingLet
public import FirTalos.Binary.ExternalEmbeddingRead

/-! # Boxing and unboxing along a heap injection

Small scalars use a common tagged value. A heap box adds a fresh pair
to the injection, even if the two heaps already differ in size.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract

variable {ρ : Renaming} {h k : H} {a b : Sc}

def boxLet (s : St) (a : Sc) (x : FVarId) (ty : ImpureType) (body : Code)
    (v : ScalarValue .bits32) : Exec St := do
  if v.type.boxIsTagged .bits32 then
    continueLet s a x ty body (← tag v.bits)
  else
    let (h, w) := alloc s.rt.heap (.boxed v)
    continueLet { s with rt.heap := h } a x ty body w

theorem box_both {s t : St} {x : FVarId} {ty : ImpureType} {body : Code}
    (states : States ρ s t) (scopes : Scopes ρ a b) (v : ScalarValue .bits32) :
    Both Next (boxLet s a x ty body v) (boxLet t b x ty body v) := by
  unfold boxLet
  split
  · exact tagLet_both states scopes v.bits
  · exact allocatedLet_both states scopes (.boxed v)

def unboxRhs (h : H) (a : Sc) (t : ImpureType) (x : FVarId) : Exec (H × Val) := do
  let .scalar ty := t | throw .invalid
  pure (h, .scalar (← unbox h (← a.get x) ty))

theorem unbox_both (heaps : Heaps ρ h k) (sc : Scopes ρ a b) (t : ImpureType) (x : FVarId) :
    Both (fun p q => HeapValueRel ρ p.1 q.1 p.2 q.2)
      (unboxRhs h a t x) (unboxRhs k b t x) := by
  cases t with
  | scalar ty =>
    unfold unboxRhs
    apply Both.bind (sc.get x)
    intro v w rel
    apply Both.bind (heaps.unbox rel ty)
    intro y z eq
    subst z
    exact .ok ⟨ρ, Extends.refl ρ, heaps, .scalar y⟩
  | _ => exact .error .invalid

end FirTalos.Binary.ExternalEmbedding
