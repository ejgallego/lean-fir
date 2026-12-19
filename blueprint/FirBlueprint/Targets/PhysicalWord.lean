import FirTalos.ConcreteRuntime

open Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The numeric payload of an encoded word keeps all 32 bits. -/
theorem word32_toNat (word : Word32) :
    (UInt32.ofNat word.value).toNat = word.value :=
  congrArg Word32.value (Word32.ofUInt32_ofNat_value word)

/-- Equal physical i32 lanes identify the same word, even when several
words represent the same semantic value. -/
theorem word32_of_i32_eq {x y : Word32}
    (eq : Wasm.Value.i32 (UInt32.ofNat x.value) = .i32 (UInt32.ofNat y.value)) :
    x = y := by
  simpa only [Word32.ofUInt32_ofNat_value] using
    congrArg Word32.ofUInt32 (Wasm.Value.i32.inj eq)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
