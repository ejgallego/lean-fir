import Fir.Compiler.ContractProbes

/-!
Two accepted programs differ only in the name of a private cached constant.
Their encoded `.wasm` bytes are identical, while `BinaryArtifact.linked`
preserves their distinct cache slots (`a` vs `b`) and `BytesOnlyRuns` keeps
execution invariant over equal bytes with equal names of the slots.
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

def artifact (c : Name) : Option BinaryArtifact :=
  (compileBinaryArtifact (source c).program #[`entry]).toOption

def slots (c : Name) : Option (Array Name) :=
  (artifact c).map (·.linked.initializers)

def bytes (c : Name) : Option (Array UInt8) :=
  (artifact c).map (·.bytes.data)

#guard accepted `a && accepted `b
#guard slots `a == some #[`a] && slots `b == some #[`b]
#guard (bytes `a).isSome && bytes `a == bytes `b

theorem equal_bytes_same_runs {Export Abi : Type}
    {lookup : ByteArray → Name → Option (Export × Abi)}
    {T : TargetModel (binaryBackend lookup)} (inv : BytesOnlyRuns T)
    {a b : BinaryArtifact} (eq : a.bytes = b.bytes) (slots : T.slots a = T.slots b) (tgt exp init beh) :
    T.Runs tgt a exp init beh ↔ T.Runs tgt b exp init beh :=
  inv tgt a b exp init beh eq slots

#print axioms equal_bytes_same_runs

end Fir.Compiler.BinaryArtifactNames
