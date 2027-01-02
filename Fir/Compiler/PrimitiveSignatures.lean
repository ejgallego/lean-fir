module

public import Fir.LeanIR.Spec.Ownership.Args
public import Fir.Wasm.ValidateLaws
import all Init.Prelude

/-!
# Checked source signatures for private primitives

The ownership checker reads the ordered type and borrow pairs. The linker
sees only the ABI projection. Keep both views of each declaration together.
The registry describes Lean's actual signatures. Membership does not
establish that a helper handles the corresponding ownership or value range.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.PrimitiveSignatures
open Lean Fir.LeanIR Fir.Wasm

structure Row where
  name : Name
  params : List (ImpureType × Bool)
  result : ImpureType

def sizeOfBorrowed (name : Name) : Row :=
  ⟨name, [(.object, true)], .tagged⟩

def stringBytes := sizeOfBorrowed `String.utf8ByteSize
def stringLength := sizeOfBorrowed `String.length
def arrayBytes := sizeOfBorrowed `ByteArray.size
def stringByte : Row :=
  ⟨`String.getUTF8Byte, [(.object, true), (.tobject, false), (.erased, false)], .scalar .uint8⟩
def negSucc : Row := ⟨`Int.negSucc, [(.tobject, false)], .tobject⟩

def rows := [stringBytes, stringLength, arrayBytes, stringByte, negSucc]

theorem unique : (rows.map Row.name).Nodup := by decide +kernel

def Row.expected (r : Row) : List Spec.RC.Expected :=
  r.params.map fun (t, borrowed) => (some t, borrowed)

/-- The same declaration check for proof consumers and executable probes. -/
def Row.Matches (r : Row) (d : Spec.Decl) : Prop :=
  d.name = r.name ∧ Spec.RC.signature d.params.toList = r.expected ∧
    ImpureType.ofExpr? d.type = some r.result

instance (r : Row) (d : Spec.Decl) : Decidable (r.Matches d) := by
  unfold Row.Matches
  infer_instance

def Declared (m : Spec.Module) (r : Row) : Prop :=
  ∃ d attr, m.program.findDecl? r.name = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore r.name attr = false ∧ r.Matches d

/-- Return evidence for the actual external declaration, including ownership.
The check uses the proposition itself, so no Boolean mirror can drift. -/
def declared? (m : Spec.Module) (r : Row) : Option (PLift (Declared m r)) := do
  match found : m.program.findDecl? r.name with
  | none => none
  | some d =>
    match ext : d.value with
    | .code _ => none
    | .extern attr =>
      if h : r.Matches d ∧ Spec.isPanicCore r.name attr = false then
        return ⟨⟨d, attr, found, ext, h.2, h.1⟩⟩
      else none

/-- Only the lowering forgets the borrow flag. A void parameter has an
erased lane, while a void return has no lane, as in ExternalTypes.signature. -/
def Row.abi (r : Row) : Signature :=
  { params := (r.params.map fun p => (impureTypeToAbiKind? p.1).getD .erased).toArray
    results := (impureTypeToAbiKind? r.result).toList.toArray }

private theorem params_abi (ps : List Spec.Param) (ts : List (ImpureType × Bool))
    (h : Spec.RC.signature ps = ts.map fun (t, borrowed) => (some t, borrowed))
    (acc : Array AbiKind) :
    (ps.map (·.type)).foldlM (fun params type => do
      match ← abiKind? type with
      | some kind => return params.push kind
      | none => return params.push .erased) acc =
      .ok (acc ++ (ts.map fun p => (impureTypeToAbiKind? p.1).getD .erased).toArray) := by
  induction ps generalizing ts acc with
  | nil => cases ts <;> simp_all [Spec.RC.signature, pure, Except.pure]
  | cons p ps ih =>
    cases ts with
    | nil => simp [Spec.RC.signature] at h
    | cons t ts =>
      simp only [Spec.RC.signature, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      have hk := abiKind?_eq_impureType_ofExpr? _ _ h.1.1
      specialize ih ts h.2 (acc.push ((impureTypeToAbiKind? t.1).getD .erased))
      cases hv : impureTypeToAbiKind? t.1 <;>
        simp [hk, hv, Bind.bind, Except.bind, pure, Except.pure, Array.push_eq_append, -Array.append_singleton] at ih ⊢ <;>
        exact ih

/-- Borrow flags are checked at the source. Lowering a matching declaration
produces the row's ABI even for erased parameters and void results. -/
theorem Row.Matches.lower {r : Row} {d : Spec.Decl} (h : r.Matches d) :
    ∃ i, externalImport d = .ok i ∧ i.declaration? = some r.name ∧ i.signature = r.abi := by
  have lane := abiKind?_eq_impureType_ofExpr? _ _ h.2.2
  have result : resultKinds d.type = .ok (impureTypeToAbiKind? r.result).toList.toArray := by
    unfold resultKinds
    rw [lane]
    cases impureTypeToAbiKind? r.result <;> rfl
  have sig : (ExternalTypes.mk (d.params.map (·.type)) d.type false).signature = .ok r.abi := by
    have ps := params_abi d.params.toList r.params h.2.1 #[]
    simp only [Array.empty_append, Bind.bind, Except.bind, pure, Except.pure] at ps
    unfold ExternalTypes.signature
    simp only [← Array.foldlM_toList, Array.toList_map, result, Bind.bind, Except.bind,
      pure, Except.pure]
    erw [ps]
    rfl
  unfold externalImport
  simp only [sig, Bind.bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, congrArg some h.1, rfl⟩

namespace Declared

variable {m : Spec.Module} {r : Row}

theorem shape (decl : Declared m r) {d : Spec.Decl}
    (found : m.program.findDecl? r.name = some d) : r.Matches d := by
  obtain ⟨_, _, known, _, _, ok⟩ := decl
  cases Option.some.inj (found.symm.trans known)
  exact ok

/-- A consumer can get the emitted lanes and the source ownership list from
one declaration lookup, without reconstructing either list. -/
theorem import_and_borrows (decl : Declared m r) {d : Spec.Decl}
    (found : m.program.findDecl? r.name = some d) :
    (∃ i, externalImport d = .ok i ∧ i.declaration? = some r.name ∧ i.signature = r.abi) ∧
    d.params.toList.map (·.borrow) = r.params.map Prod.snd := by
  have h := decl.shape found
  have eq := congrArg (List.map Prod.snd) h.2.1
  exact ⟨h.lower, by simpa [Spec.RC.signature, Row.expected, Function.comp_def] using eq⟩

end Declared
end Fir.Compiler.PrimitiveSignatures
