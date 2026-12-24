import Fir.Compiler.ContractProbes

/-!
Two accepted programs differ only in the name of a private cached constant.
They have different cache slots and the same bytes.
-/

namespace Fir.Compiler.BinaryArtifactNames
open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.ContractProbes
open Lean.Compiler.LCNF.ImpureType (object tobject)

def cached (c : Name) : Spec.Decl :=
  { constDecl with
    name := c, type := object
    value := .code (.let ⟨y,`y,object,.lit (.str "x")⟩ (.return y)) }

def reader (c : Name) : Spec.Decl :=
  { constDecl with
    name := `entry, type := object, params := #[⟨⟨`p⟩, `p, tobject, true⟩]
    value := .code (.let ⟨y,`y,object,.fap c #[]⟩ (.return y)) }

def source (c : Name) : Spec.Module := Spec.Module.ofProgram ⟨#[cached c, reader c]⟩ fun n =>
  if n == c then { initClass := .closedLazy } else { initClass := .regular }

def accepted (c : Name) : Bool :=
  (Spec.checkTier1Ownership .bits32 (source c) `entry).isOk &&
    Fir.Wasm.supportedProgram (source c).program

def slots (c : Name) : Option (Array Name) :=
  (lowerWithTailCalls (source c).program).toOption.map (·.initializers)

def bytes (c : Name) : Option (Array UInt8) :=
  (compileBinary (source c).program #[`entry]).toOption.map (·.data)

#guard accepted `a && accepted `b
#guard slots `a == some #[`a] && slots `b == some #[`b]
#guard (bytes `a).isSome && bytes `a == bytes `b

end Fir.Compiler.BinaryArtifactNames
