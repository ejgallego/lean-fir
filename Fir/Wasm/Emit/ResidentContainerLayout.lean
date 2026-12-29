import Fir.Wasm.Concrete.RuntimeLayout

namespace Fir.Wasm.Emit.ResidentContainerLayout

/-- ASCII `ARRY`, stored in an ordinary resident Array's `opaque.aux0`. -/
def arrayMarker : UInt32 := 0x41525259

/-- ASCII `BYTE`, stored in a packed resident ByteArray's `aux0`. -/
def byteArrayMarker : UInt32 := 0x42595445

/-- Maximum logical byte capacity (`2^31 - 1`) for resident `String` and
`ByteArray` objects on Wasm32 so byte sizes and capacities stay within the
immediate tagged `Nat` range (`≤ maxImmediatePayload`). -/
def maxContainerBytes : Nat := 2 ^ 31 - 1

#guard maxContainerBytes == 0x7fffffff

end Fir.Wasm.Emit.ResidentContainerLayout
