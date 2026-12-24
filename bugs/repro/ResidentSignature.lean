import Fir.Compiler.ContractProbes

/-!
A reachable unary external can use the name of a binary resident helper.
The implication below connects the executable probe to the full binary
coverage goal for *any* export decoder.
-/

namespace Fir.Compiler.ResidentSignatureProbe
open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Wasm
open Lean.Compiler.LCNF.ImpureType (tobject)

private def x : FVarId := ⟨`x⟩

private def unary : Spec.Decl :=
  { constDecl with params := #[⟨x, `x, tobject, false⟩] }

private def caller (name : Name) : Spec.Decl :=
  { unary with value := .code (.let ⟨y, `y, tobject, .fap name #[.fvar x]⟩ (.return y)) }

private def external (name : Name) : Spec.Decl :=
  { unary with name, value := .extern ⟨[]⟩ }

def source (name : Name) := Spec.Module.ofProgram
  ⟨#[caller name, external name]⟩ fun _ => { initClass := .regular }

def admitted (name : Name) : Bool :=
  (Spec.checkTier1Ownership .bits32 (source name) `zero).isOk &&
    supportedProgram (source name).program &&
    Emit.ResidentLinker.closedApplicationExternalDeclarations.contains name &&
    !Emit.ExternalRuntime.mathDeclarations.contains name

theorem admitted_implies_supported {Export Abi : Type}
    (lookup : ByteArray → Name → Option (Export × Abi))
    {name : Name} (h : admitted name = true) :
    Accepted (source name) `zero ∧
    (binaryBackend lookup).Supported (source name).program #[`zero] := by
  simp only [admitted, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨ok, supported⟩, present⟩, absent⟩ := h
  refine ⟨?_, ⟨supported, by simp, ?_⟩, ?_⟩
  · unfold Accepted
    cases chk : Spec.checkTier1Ownership .bits32 (source name) `zero with
    | error e => rw [chk] at ok; cases ok
    | ok u => cases u; rfl
  · intro entry mem
    simp at mem
    subst entry
    exact ⟨caller name, by simp [source, Spec.Module.ofProgram], rfl, _, rfl⟩
  · intro d mem attr isExt
    simp [source, Spec.Module.ofProgram] at mem
    rcases mem with rfl | rfl
    · cases isExt
    · change name ∈ _ ∧ name ∉ _
      exact ⟨Array.contains_iff_mem.mp present, fun mem =>
        Bool.false_ne_true (absent.symm.trans (Array.contains_iff_mem.mpr mem))⟩

theorem coverage_requires_bytes {Export Abi : Type}
    (lookup : ByteArray → Name → Option (Export × Abi))
    {name : Name} (admitName : admitted name = true)
    (covers : Covers (binaryBackend lookup)) :
    (compileBinary (source name).program #[`zero]).isOk = true := by
  obtain ⟨ok, supported⟩ := admitted_implies_supported lookup admitName
  obtain ⟨art⟩ := covers _ _ _ ok supported (by simp)
  have eq := art.compiled
  simp only [binaryBackend] at eq
  cases c : compileBinary (source name).program #[`zero] with
  | error e => simp [c, Bind.bind, Except.bind] at eq
  | ok bytes => rfl

def probe (name : Name) : String :=
  let p := (source name).program
  let status := match compileBinary p #[`zero] with
    | .ok bytes => s!"{bytes.size} bytes"
    | .error e => e
  s!"{name}: admitted={admitted name}, lowered={(lowerWithTailCalls p).isOk}, {status}"

#eval [`Nat.add, `String.decEq, `Int.neg].map probe
#print axioms coverage_requires_bytes

end Fir.Compiler.ResidentSignatureProbe
