import FirTalos.Binary.ByteArrayCopySliceRun
import FirTalos.Binary.ByteArrayCopySliceService
import FirTalos.Binary.ByteArrayCopySliceSite
import FirTalos.Binary.JointRows

/-!
# `ByteArray.copySlice` in the owned joint table

Assembles the unconditional `HelperEntry callPrimitives callHost` for
`ByteArray.copySlice` at Lean `v4.37.1`'s LCNF impure signature
`(src : @& ByteArray) → (srcOff : Nat) → (dest : ByteArray) → (destOff : Nat) → (len : Nat) → (exact : Bool) → ByteArray`,
using `byteArrayCopySliceHostIn` (`byteArrayCopySliceReply`) and the linked Wasm
helper `copySliceTrusted`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayCopySlice

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Binary.ByteArrayCopySliceRun

/-- **Unconditional `HelperEntry callPrimitives callHost`** for `ByteArray.copySlice`. -/
noncomputable def entry : HelperEntry callPrimitives callHost :=
  let base : HelperEntry callPrimitives byteArrayCopySliceHostIn := {
    covers m t := ∃ n, t = .declaration n ∧ ByteArrayCopySliceTyped m n
    owns t := t = .declaration ``ByteArray.copySlice
    owned := fun ⟨_, eq, hNm, _⟩ => by rw [eq, hNm]
    make := byteArrayCopySliceMake
    scratch _ := []
    reserved := by rintro _ _ h; cases h
    names := by rintro _ _ ⟨_, eq, rfl, _⟩ ⟨_, bad⟩; cases eq; cases bad
    ordinary := by
      rintro m n d attr ⟨_, eq, rfl, _, _, known, other, quiet, _⟩ found ext
      cases eq
      cases Option.some.inj (found.symm.trans known)
      cases ext.symm.trans other
      exact quiet
    free := by
      rintro _ _ _ _ ⟨_, _, rfl⟩ f hf
      rw [List.mem_singleton.mp hf]
      exact (byteArrayCopySliceHelpers_invariants Binary.LinkerByteArray.copySliceTrusted
        (by simp [byteArrayCopySliceHelpers])).free
    falls := by
      rintro _ _ _ _ ⟨_, rfl, _⟩
      simp [Linker.Falls, Linker.flows, Linker.flowsOne]
    served := {
      total := fun w prog ⟨_, eq, sig⟩ => by cases eq; exact byteArrayCopySlice_served.total w prog sig
      related := fun prog ⟨_, eq, sig⟩ => by cases eq; exact byteArrayCopySlice_served.related prog sig }
    installed := byteArrayCopySliceInstalled
    operates := byteArrayCopySliceOperates }
  base.move (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) byteArrayCopySlice_same

end FirTalos.Linking.Joint.ByteArrayCopySlice
