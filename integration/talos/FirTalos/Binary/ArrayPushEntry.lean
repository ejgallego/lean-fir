import FirTalos.Binary.ArrayPushSite

/-!
# An owned helper entry for private Array.push

The entry owns just the push declaration. Its installation proof can be
shared by the other out-of-line writes without adding any of them to the
table.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayWrite

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Linking FirTalos.Linking.Joint.ArrayPushSite
open FirTalos.Binary.LinkerArrayWrite

/-- The compiler's consuming host implements push on either erased binder. -/
noncomputable def pushEntry
    (domain : Spec.argTypes .bits32 ``Array.push = some [.any, .array, .any]) :
    HelperEntry callPrimitives callHost :=
  outOfLineEntry (owns := (· = ``Array.push)) (typed := ArrayPushTyped)
    (by rintro _ rfl; exact .inr (.inr (.inl rfl)))
    (by
      rintro m _ ⟨rfl, erased, declared⟩
      exact ⟨rfl, pushRow erased, rfl, declared⟩)
    (push_served domain) (arrayPushOperates (push_served domain)) (push_same domain)

end FirTalos.Linking.Joint.ArrayWrite
