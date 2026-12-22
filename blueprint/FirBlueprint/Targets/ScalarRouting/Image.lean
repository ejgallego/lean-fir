import FirBlueprint.Targets.UnifiedFragmentAcceptance
import FirBlueprint.Targets.InputEncode

/-!
# Scalar routing

This fragment moves scalar parameters through branches, calls and
returns. It has no arithmetic, allocation or external calls. A declaration
may call itself. None of the checks below follow a call recursively.

The ordinary compiler owns validation, lowering, adaptation and host resolution.
An image retains one result of that pipeline and the selected export's
calling convention. A run always starts with the fresh store.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open private caseBodySmaller from FirBlueprint.Contracts.UnifiedFragment

namespace Fir.Scalar

/-- Scalar routing permits internal calls only. The visible-call extension
uses `allow` to admit external declarations with a word signature. -/
def checkSite (p : ImpureProgram) (value : LCNF.LetValue .impure)
    (allow : LCNF.Decl .impure → Bool := fun _ => false) : Bool :=
  match value with
  | .fap name args =>
    match p.findDecl? name with
    | none => false
    | some d =>
      match d.value with
      | .code _ => !args.isEmpty && args.size == d.params.size
      | .extern _ => allow d && !args.isEmpty && args.size == d.params.size
  | _ => false

/-- The recursion follows finite syntax only, even on a recursive call. -/
def checkBody (p : ImpureProgram) (tags : List UInt8) (code : LCNF.Code .impure)
    (allow : LCNF.Decl .impure → Bool := fun _ => false) : Bool :=
  match code with
  | .return _ => true
  | .let d tail => checkSite p d.value allow && checkBody p tags tail allow
  | .cases cs =>
    (tags.all fun b => (chooseAlt b.toNat cs.alts.toList).isSome) &&
    cs.alts.attach.all fun alt => checkBody p tags alt.val.getCode allow
  | _ => false
termination_by sizeOf code
decreasing_by
  all_goals first | exact caseBodySmaller _ _ alt.property | simp_wf

/-- Check all declaration bodies. The optional list of bytes is a
coverage policy for case analysis. An empty list makes no coverage
demand. Only available ABI kinds are inspected here. The compiler
checks well-formedness. By default only internal calls are allowed. -/
def accepts (p : ImpureProgram) (tags : List UInt8)
    (allow : LCNF.Decl .impure → Bool := fun _ => false) : Bool :=
  p.decls.all fun d =>
    (effectiveDeclarationResultKind? d).all (·.isScalar) &&
      (declarationParameterKinds? p d).all (fun ks => ks.all (·.isScalar)) &&
        match d.value with
        | .code code => checkBody p tags code allow
        | .extern _ => true

/-- A positive-arity code entry with a scalar result, and the program
shape. Uncalled declarations can be void. This test alone does not
establish that the input is valid LCNF or that compilation succeeds. -/
def eligible (p : ImpureProgram) (e : Name) : Bool :=
  accepts p [] && (p.findDecl? e).any fun d =>
    FirBlueprint.Contracts.CoreFragment.isCodeDecl d &&
      0 < d.params.size && (effectiveDeclarationResultKind? d).isSome

/-- A sufficient source-only guarantee for successful compilation.
The executable also accepts programs outside this smaller contract. -/
def admitSource (p : ImpureProgram) (e : Name) : Bool :=
  eligible p e && checkUnifiedProgram p e

/-- The production artifact and the small amount of call data needed after
compilation. The image retains the symbolic module, adapted target and
host environment. It needs no extra copy of the input program. -/
structure Image where
  compiled : UnifiedCompilation
  index : Nat
  params : Array AbiKind
  result : AbiKind

/-- Select the export and its ABI from the same production package. -/
def select? (p : ImpureProgram) (e : Name) (c : UnifiedCompilation) : Option Image := do
  let index ← c.target.wasmModule.findExport e.toString
  let d ← p.findDecl? e
  let params ← declarationParameterKinds? p d
  let result ← effectiveDeclarationResultKind? d
  return ⟨c, index, params, result⟩

def Image.initial (a : Image) (provider : ConcreteExternalImpl) : _root_.Wasm.Store Host :=
  initialStore a.compiled.symbolic a.compiled.target.wasmModule provider

def Image.encode (a : Image) (args : Array Value) : Option (List _root_.Wasm.Value) :=
  encodeStack? (encodeInput? {}) a.params.toList args.toList

/-- Fresh invocation on the entire ABI. A missing result means failure to
encode the inputs. In particular, exhaustion and traps have distinct replies. -/
def Image.run? (a : Image) (provider : ConcreteExternalImpl) (xs : Array Value) (gas : Nat) :
    Option (_root_.Wasm.Result Host) :=
  (a.encode xs).map fun inputs => _root_.Wasm.run gas a.compiled.target.wasmModule a.index
    (a.initial provider) inputs a.compiled.hosts.env

end Fir.Scalar
