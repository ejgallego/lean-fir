import FirBlueprint.Targets.NatFragmentNamed

/-! Read a single affine response and every allocation expression directly
from the two-parameter Nat program. Run this analysis once per entry. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

structure Form where
  x : Nat
  y : Nat
  constant : Nat
  deriving Repr, DecidableEq

def Form.atPair (f : Form) (a b : Nat) : Nat := f.x * a + f.y * b + f.constant

def Form.plus (f g : Form) : Form := ⟨f.x + g.x, f.y + g.y, f.constant + g.constant⟩

theorem Form.sum (f g : Form) (a b : Nat) :
    (f.plus g).atPair a b = f.atPair a b + g.atPair a b := by
  simp only [atPair, plus, Nat.add_mul]
  omega

structure Formula where
  answer : Form
  allocations : List Form
  deriving Repr, DecidableEq

def Formula.bytes (f : Formula) (a b : Nat) : Nat :=
  (f.allocations.map fun row => naturalAllocationBytes (row.atPair a b)).sum

def Formula.prepend (f : Formula) (row : Form) : Formula :=
  { f with allocations := row :: f.allocations }

def writeForm (values : Name → Form) (id : FVarId) (f : Form) : Name → Form :=
  fun key => if key = id.name then f else values key

def inputForms (left right : FVarId) : Name → Form :=
  writeForm (writeForm (fun _ => ⟨0, 0, 0⟩) left ⟨1, 0, 0⟩) right ⟨0, 1, 0⟩

/-- All syntactic let binders contribute to the cost, even when returning
an earlier value. Only a checked fragment gives meaning to the fallback. -/
def analyze (values : Name → Form) : LCNF.Code .impure → Formula
  | .return id => ⟨values id.name, []⟩
  | .let decl tail =>
    let f := match decl.value with
      | .lit (.nat n) => Form.mk 0 0 n
      | .fap _ args => match args.toList with
        | [.fvar x, .fvar y] => (values x.name).plus (values y.name)
        | _ => ⟨0, 0, 0⟩
      | _ => ⟨0, 0, 0⟩
    (analyze (writeForm values decl.fvarId f) tail).prepend f
  | _ => ⟨⟨0, 0, 0⟩, []⟩

def formula (program : Fir.LeanIR.ImpureProgram) (entry : Name) : Formula :=
  match program.findDecl? entry with
  | some decl => match decl.params.toList, decl.value with
    | [a, b], .code body => analyze (inputForms a.fvarId b.fvarId) body
    | _, _ => ⟨⟨0, 0, 0⟩, []⟩
  | none => ⟨⟨0, 0, 0⟩, []⟩

def specialize (values : Name → Form) (a b : Nat) : Name → Nat :=
  fun key => (values key).atPair a b

theorem specialize_write (values : Name → Form) (id : FVarId) (f : Form) (a b : Nat) :
    specialize (writeForm values id f) a b =
      bindNatural (specialize values a b) id (f.atPair a b) := by
  funext key
  simp [specialize, writeForm, bindNatural]
  split <;> rfl

theorem specialize_input (x y : FVarId) (a b : Nat) :
    specialize (inputForms x y) a b = inputNaturals x y a b := by
  simp [inputForms, inputNaturals, specialize_write, Form.atPair]
  congr 2
  funext key
  simp [specialize, Form.atPair]

theorem analyzeBytes (valid : SourceCode borrowed produced code)
    (values : Name → Form) (a b : Nat) :
    (analyze values code).bytes a b = allocationBytes (specialize values a b) code := by
  induction valid generalizing values with
  | ret => simp [analyze, Formula.bytes, allocationBytes]
  | literal value _ _ ih =>
    rw [analyze, allocationBytes, value]
    simp only [Formula.prepend, Formula.bytes, List.map_cons, List.sum_cons]
    simp only [Formula.bytes] at ih
    rw [ih, specialize_write]
    simp [Form.atPair]
  | add value _ _ _ _ ih =>
    rw [analyze, allocationBytes, value]
    simp only [Formula.prepend, Formula.bytes, List.map_cons, List.sum_cons]
    simp only [Formula.bytes] at ih
    rw [ih, specialize_write, Form.sum]
    rfl

theorem EntryProfile.formula_eq (p : EntryProfile program entryName) :
    formula program entryName = analyze (inputForms p.left.fvarId p.right.fvarId) p.code := by
  simp [formula, p.findEntry, p.entryCode, p.entryParams]

theorem EntryProfile.formula_bytes (p : EntryProfile program entryName) (a b : Nat) :
    (formula program entryName).bytes a b = namedAllocationBytes program entryName a b := by
  rw [p.formula_eq, analyzeBytes p.sourceCode, specialize_input, p.allocationBytes_eq]

end FirBlueprint.Targets.NatFragment
