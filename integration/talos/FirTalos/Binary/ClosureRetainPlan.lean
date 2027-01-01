module

public import FirTalos.Binary.LinkerClosureRead

/-! Memory effects and the resolved call of each capture in a shared take.
The slots are read in descriptor order, after the parent count change and
after retaining the preceding captures. -/

@[expose] public section
set_option autoImplicit false
namespace FirTalos.Linking
open Wasm Fir.Wasm Fir.Wasm.Concrete

def ClosureRetainPlan (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction)
    (bits : UInt32) (out : Mem) : List AbiKind → Nat → Store Unit → Prop
  | [], _, b => out = b.mem
  | kind :: kinds, j, b =>
    if kind.isObjectField then
      let off := UInt32.ofNat (headerBytes + captureSlotBytes * j)
      let w := b.mem.read32 (bits + off)
      bits.toNat + off.toNat + 4 ≤ b.mem.pages * 65536 ∧
      ∃ name i mem,
        φ (.call (.runtime (.inc 1 true))) = .call (.declaration name) ∧
        FirTalos.callIndex? sm (.declaration name) = some i ∧
        (w = 0 → mem = b.mem) ∧
        (w ≠ 0 → TerminatesWith {} n i b [.i32 w]
          (fun st vs => st = { b with mem := mem } ∧ vs = [])) ∧
        ClosureRetainPlan sm n φ bits out kinds (j + 1) { b with mem := mem }
    else ClosureRetainPlan sm n φ bits out kinds (j + 1) b

end FirTalos.Linking
