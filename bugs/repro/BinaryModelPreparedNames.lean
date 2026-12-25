import FirTalos.Binary.BinaryModel

/-!
Regression for `bugs/FIR-BUG-wasm-none-binary-model-prepared-names.md`.
The linked initializer has a prepared name. The cache slot keeps the source name.
-/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel
open Lean.Compiler.LCNF

namespace BinaryModelPreparedNames

private def par (n : Name) (t : Expr) (borrow : Bool := false) : Param .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, borrow := borrow }

private def ld (n : Name) (t : Expr) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := ⟨n⟩, binderName := n, type := t, value := v }

private def cachedStr (c : Name) : Spec.Decl :=
  { name := c, levelParams := [], type := ImpureType.object, params := #[]
    value := .code (.let (ld `s ImpureType.object (.lit (.str "x"))) (.return ⟨`s⟩))
    inlineAttr? := none }

private def readerDecl (c : Name) : Spec.Decl :=
  { name := `entry, levelParams := [], type := ImpureType.object
    params := #[par `p ImpureType.tobject true]
    value := .code (.let (ld `y ImpureType.object (.fap c #[])) (.return ⟨`y⟩))
    inlineAttr? := none }

def program : ImpureProgram := { decls := #[cachedStr `fir_const, readerDecl `fir_const] }
def mod : Spec.Module := Spec.Module.ofProgram program fun n =>
  if n == `fir_const then { initClass := .closedLazy } else { initClass := .regular }

def report : IO Unit := do
  IO.println s!"tier1 accepted: {(Spec.checkTier1Ownership .bits32 mod `entry).isOk}"
  match compileBinaryArtifact program #[`entry] with
  | .error e => IO.println s!"compile error: {e}"
  | .ok art =>
    IO.println s!"prepared initializer: {art.linked.initializers.contains (Fir.Wasm.Symbol.binaryName `fir_const)}"
    IO.println s!"source name in binarySlots: {decide (`fir_const ∈ binarySlots art)}"
    IO.println s!"binaryName in binarySlots: {decide (Fir.Wasm.Symbol.binaryName `fir_const ∈ binarySlots art)}"

/-- info: tier1 accepted: true
prepared initializer: true
source name in binarySlots: true
binaryName in binarySlots: false -/
#guard_msgs in
#eval report

end BinaryModelPreparedNames
