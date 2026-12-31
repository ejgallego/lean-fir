import FirTalos.Binary.ByteArrayPushRun
import FirTalos.Binary.ByteArrayPushService
import FirTalos.Binary.ByteArrayPushSite
import FirTalos.Binary.JointRows

/-!
# `ByteArray.push` in the owned joint table

Assembles the unconditional `HelperEntry callPrimitives callHost` for
`ByteArray.push` at Lean `v4.37.1`'s LCNF impure signature
`(bs : ByteArray) → (b : UInt8) → ByteArray`, using the capacity-preserving
host `byteArrayPushHostIn` (`byteArrayPushReply`) and the linked Wasm helper
`pushTrusted`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayPush

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Binary.ByteArrayPushRun

/-- **Unconditional `HelperEntry callPrimitives callHost`** for `ByteArray.push`. -/
noncomputable def entry : HelperEntry callPrimitives callHost :=
  let base : HelperEntry callPrimitives byteArrayPushHostIn := {
    covers m t := ∃ n, t = .declaration n ∧ ByteArrayPushTyped m n
    owns t := t = .declaration ``ByteArray.push
    owned := fun ⟨_, eq, hNm, _⟩ => by rw [eq, hNm]
    make := byteArrayPushMake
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
      exact (byteArrayPushHelpers_invariants Binary.LinkerByteArray.pushTrusted
        (by simp [byteArrayPushHelpers])).free
    falls := by
      rintro _ _ _ _ ⟨_, rfl, _⟩
      simp [Linker.Falls, Linker.flows, Linker.flowsOne]
    served := {
      total := fun w prog ⟨_, eq, sig⟩ => by cases eq; exact byteArrayPush_served.total w prog sig
      related := fun prog ⟨_, eq, sig⟩ => by cases eq; exact byteArrayPush_served.related prog sig }
    installed := byteArrayPushInstalled
    operates := byteArrayPushOperates byteArrayPush_served }
  base.move (fun ⟨n, eq, _⟩ => ⟨n, eq⟩) byteArrayPush_same

end FirTalos.Linking.Joint.ByteArrayPush
