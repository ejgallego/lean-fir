namespace Fir.LcnfCWasm.VerticalSliceBits32

/-!
Self-contained `bits32` Emscripten differential oracle mirroring BOTH real
Phase-2 compiled control fixtures on `main`:
1. `Fir.Compiler.VerticalSliceBits32` (`SliceMode`, `SliceBox`, `slicePulse`,
   `wrapBox`, `unwrapBox`, `spinSilent`, `pulseLoop`, `sliceEntry`).
2. `Fir.Compiler.ControlReusePreservedScalar` (`ReuseBox`, `updateReuseBox`).
-/

/-! ## 1. `VerticalSliceBits32` Exact Control Fixture -/

inductive SliceMode where
  | normal
  | silent
  | reactive

inductive SliceBox where
  | empty
  | wrap (val : Nat)

@[extern "fir_slice_io"]
opaque slicePulse (v : Nat) : Nat

@[noinline]
def wrapBox (v : Nat) : SliceBox :=
  .wrap v

@[noinline]
def unwrapBox (b : SliceBox) (fallback : Nat) : Nat :=
  match b with
  | .empty => fallback
  | .wrap x => x

@[noinline]
partial def spinSilent (mode : SliceMode) (v : Nat) : Nat :=
  match mode with
  | .normal => v
  | .silent => spinSilent mode v
  | .reactive => v

@[noinline]
partial def pulseLoop (v : Nat) : Nat :=
  pulseLoop (slicePulse v)

@[noinline]
def sliceEntry (mode : SliceMode) (v : Nat) : Nat :=
  match mode with
  | .normal =>
      let b := wrapBox v
      unwrapBox b v
  | .silent =>
      spinSilent mode v
  | .reactive =>
      pulseLoop v

/-! ## 2. `ControlReusePreservedScalar` Exact Control Fixture -/

structure ReuseBox where
  obj : Nat
  keepU : USize
  keepS : UInt32
  modS : UInt32

@[noinline]
private def mkReuseBox (obj : Nat) (keepU : USize) (keepS modS : UInt32) : ReuseBox :=
  { obj, keepU, keepS, modS }

@[noinline]
def updateReuseBox (b : ReuseBox) (newMod : UInt32) : ReuseBox :=
  match b with
  | .mk obj keepU keepS _ => .mk obj keepU keepS newMod

/-! ## 3. Deterministic Hashing & C-ABI Oracle Exports -/

private def fnvOffset : UInt64 := 14695981039346656037
private def fnvPrime : UInt64 := 1099511628211

private def mix64 (acc x : UInt64) : UInt64 :=
  (acc ^^^ x) * fnvPrime

private def mkNatValue (lo shift : UInt32) : Nat :=
  if shift == 0 then
    lo.toNat
  else
    (1 <<< shift.toNat) + lo.toNat

private def hashNat (acc : UInt64) (n : Nat) : UInt64 :=
  let lo := n.toUInt64
  let hi := (n >>> 64).toUInt64
  mix64 (mix64 acc lo) hi

private def hashReuseBox (acc : UInt64) (b : ReuseBox) : UInt64 :=
  let h0 := hashNat acc b.obj
  let h1 := mix64 h0 b.keepU.toUInt64
  let h2 := mix64 h1 b.keepS.toUInt64
  mix64 h2 b.modS.toUInt64

@[noinline]
private def combineReuseBoxes (updated original : ReuseBox) : UInt64 :=
  hashReuseBox (hashReuseBox fnvOffset updated) original

@[export fir_lcnf_c_vertical_slice_usize_bits]
def usizeBits (_ : UInt32) : UInt32 :=
  System.Platform.numBits.toUInt32

@[export fir_lcnf_c_vertical_slice_normal_direct]
def sliceNormalDirect (v : UInt32) : UInt32 :=
  (sliceEntry .normal v.toNat).toUInt32

@[export fir_lcnf_c_vertical_slice_normal_nat]
def sliceNormalNat (lo shift : UInt32) : UInt64 :=
  let v := mkNatValue lo shift
  hashNat fnvOffset (sliceEntry .normal v)

@[export fir_lcnf_c_vertical_slice_unwrap_empty]
def sliceUnwrapEmpty (fallback : UInt32) : UInt32 :=
  (unwrapBox .empty fallback.toNat).toUInt32

@[export fir_lcnf_c_vertical_slice_spin_non_silent]
def sliceSpinNonSilent (modeTag v : UInt32) : UInt32 :=
  let mode := if modeTag == 2 then SliceMode.reactive else SliceMode.normal
  (spinSilent mode v.toNat).toUInt32

@[export fir_lcnf_c_vertical_slice_reactive]
def sliceReactive (v : UInt32) : UInt32 :=
  (sliceEntry .reactive v.toNat).toUInt32

@[export fir_lcnf_c_reuse_box_exclusive]
def reuseBoxExclusive
    (objLo objShift keepU keepDeltaU keepS oldMod newMod : UInt32) : UInt64 :=
  let obj := mkNatValue objLo objShift
  let ku := keepU.toUSize + keepDeltaU.toUSize
  let b := mkReuseBox obj ku keepS oldMod
  let updated := updateReuseBox b newMod
  hashReuseBox fnvOffset updated

@[export fir_lcnf_c_reuse_box_shared]
def reuseBoxShared
    (objLo objShift keepU keepDeltaU keepS oldMod newMod : UInt32) : UInt64 :=
  let obj := mkNatValue objLo objShift
  let ku := keepU.toUSize + keepDeltaU.toUSize
  let original := mkReuseBox obj ku keepS oldMod
  let updated := updateReuseBox original newMod
  combineReuseBoxes updated original

end Fir.LcnfCWasm.VerticalSliceBits32
