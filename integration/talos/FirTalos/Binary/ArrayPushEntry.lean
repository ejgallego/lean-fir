import FirTalos.Binary.ArrayPushSite
import FirTalos.Binary.JointRows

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

private noncomputable def pushBase
    (domain : Spec.argTypes .bits32 ``Array.push = some [.any, .array, .any]) :
    HelperEntry callPrimitives (fun m => arrayWriteHostIn #[] m) where
  covers m t := ∃ n, t = .declaration n ∧ ArrayPushTyped m n
  owns t := t = .declaration ``Array.push
  owned := by
    rintro _ _ ⟨_, rfl, rfl, _⟩
    rfl
  make := arrayWriteOutOfLineMutMake
  scratch _ := []
  reserved := by rintro _ _ h; cases h
  names := by
    rintro _ n ⟨_, eq, typed⟩
    cases eq
    rw [typed.1]
    rintro ⟨_, bad⟩
    cases bad
  ordinary := by
    rintro m n d attr ⟨_, eq, typed⟩ found ext
    cases eq
    obtain ⟨rfl, _, _, _, known, other, ordinary, _⟩ := typed
    cases Option.some.inj (found.symm.trans known)
    cases ext.symm.trans other
    exact ordinary
  free := by
    rintro _ _ _ _ ⟨n, _, own, _, rfl⟩ f hf
    rw [List.mem_singleton.mp hf]
    exact (arrayWriteOwnHelpers_invariants (.inl (arrayWriteOutOfLineMutOwn_to_outOfLine own))
      (arrayWriteHelper n) own.helpers).free
  falls := by
    rintro _ _ _ _ ⟨_, _, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := fun w prog ⟨_, eq, sig⟩ => by cases eq; exact (push_served domain).total w prog sig
    related := fun prog ⟨_, eq, sig⟩ => by cases eq; exact (push_served domain).related prog sig }
  installed := arrayWriteOutOfLineMutInstalled.restrict (by rintro _ rfl; exact ⟨_, rfl, .inl rfl⟩)
  operates := arrayPushOperates (push_served domain)

/-- Transfer the complete helper proof to the compiler's consuming host. -/
noncomputable def pushEntry
    (domain : Spec.argTypes .bits32 ``Array.push = some [.any, .array, .any]) :
    HelperEntry callPrimitives callHost :=
  (pushBase domain).move (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) (push_same domain)

end FirTalos.Linking.Joint.ArrayWrite
