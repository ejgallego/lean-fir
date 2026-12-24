import Lean
import Fir.Wasm.Emit.ResidentLinker

/-!
Reproduction for `FIR-BUG-wasm-none-constructor-field-limit-trap`.

`WIDE_WASM=out.wasm lake env lean --run bugs/repro/WideConstructor.lean` writes the
closed module and prints the native results. In the module `drop32(5)` returns 36
and `drop33(5)` traps.
-/

open Lean Lean.Elab.Command
open Fir.Wasm.Emit

structure Wide32 where
  (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 : Nat)

@[noinline] def make32 (x : Nat) : Wide32 :=
  ⟨x, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31⟩

@[noinline] def drop32 (x : UInt32) : UInt32 :=
  let w := make32 x.toNat
  (w.f0 + w.f31).toUInt32

structure Wide33 where
  (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 : Nat)

@[noinline] def make33 (x : Nat) : Wide33 :=
  ⟨x, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32⟩

@[noinline] def drop33 (x : UInt32) : UInt32 :=
  let w := make33 x.toNat
  (w.f0 + w.f32).toUInt32

private def entries : Array Name := #[``drop32, ``drop33]

run_cmd do
  let source ← liftCoreM <| Source.compileEntriesFinalCapturedInternalized entries
    ResidentLinker.closedApplicationRetainedExternalNames
  let link := fun module => ResidentLinker.linkModule
    (ResidentLinker.closedApplicationAvailablePolicy module entries) module
  let artifact ← match ← liftCoreM <|
      Source.compileModuleArtifactWithExports source entries link with
    | .ok artifact => pure artifact
    | .error error => throwError "refused: {repr error}"
  let some path := ← liftIO <| IO.getEnv "WIDE_WASM" | throwError "set WIDE_WASM"
  liftIO <| IO.FS.writeBinFile path artifact.bytes

def main : IO Unit := IO.println s!"native: drop32 {drop32 5}, drop33 {drop33 5}"
