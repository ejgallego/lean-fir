import Fir.Wasm.Emit.Binary

namespace FirExamples.SelfHostEncode

open Lean Fir.Wasm

/-- Build a symbolic FIR Wasm module exporting `addK (x : uint32) : uint32 := x + k`,
run FIR's real `Fir.Wasm.Emit.encode` (symbolic validation + binary encoding)
inside Wasm32, and return the emitted standalone Wasm binary. -/
def emitAddConstWasm (k : UInt32) : ByteArray :=
  let xId : FVarId := ⟨`x⟩
  let fn : Function := {
    name := `addK
    params := #[(xId, .uint32)]
    results := #[.uint32]
    locals := #[]
    body := [
      .localGet xId,
      .i32Const .uint32 k,
      .i32Add,
      .ret
    ]
  }
  let mod : Fir.Wasm.Module := {
    imports := #[]
    globals := #[]
    functions := #[fn]
    initializers := #[]
    runtimeOperations := #[]
    exports := #[`addK]
  }
  match Fir.Wasm.Emit.encode mod with
  | .ok bytes => bytes
  | .error _ => ByteArray.empty

end FirExamples.SelfHostEncode
