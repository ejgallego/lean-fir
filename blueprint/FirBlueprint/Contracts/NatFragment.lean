import Fir.LeanIR.Phase

/-!
# A finite Nat source fragment on actual final impure LCNF

This module checks source syntax and ownership independently of representation
annotations. Its semantic signature is fixed by the rules: every name denotes
a Nat, literals introduce their natural, and the only call is binary Nat.add.
No compilation, host implementation or execution fact is input evidence.
-/

open Lean Lean.Compiler

namespace FirBlueprint.Contracts.NatFragment

/-- Source binding identity agrees with the interpreter's name-based lookup. -/
abbrev Scope := List Name

/-- A syntax-directed, borrowed-read/locally-owned-return source judgement.
The two addition operands may coincide. Annotations are intentionally absent. -/
inductive SourceCode (borrowed : Scope) : Scope → LCNF.Code .impure → Prop where
  | ret {produced : Scope} {result : FVarId}
      (owned : result.name ∈ produced) :
      SourceCode borrowed produced (.return result)
  | literal {produced : Scope} {decl : LCNF.LetDecl .impure}
      {tail : LCNF.Code .impure} {natural : Nat}
      (value : decl.value = .lit (.nat natural))
      (fresh : decl.fvarId.name ∉ borrowed ++ produced)
      (next : SourceCode borrowed (decl.fvarId.name :: produced) tail) :
      SourceCode borrowed produced (.let decl tail)
  | add {produced : Scope} {decl : LCNF.LetDecl .impure}
      {tail : LCNF.Code .impure} {left right : FVarId}
      (value : decl.value = .fap ``Nat.add #[.fvar left, .fvar right])
      (leftScoped : left.name ∈ borrowed ++ produced)
      (rightScoped : right.name ∈ borrowed ++ produced)
      (fresh : decl.fvarId.name ∉ borrowed ++ produced)
      (next : SourceCode borrowed (decl.fvarId.name :: produced) tail) :
      SourceCode borrowed produced (.let decl tail)

/-- A structural producer check. It does not execute or compile the program. -/
def checkSourceCode (borrowed produced : Scope) : LCNF.Code .impure → Bool
  | .return result => decide (result.name ∈ produced)
  | .let decl tail =>
    let fresh := decide (decl.fvarId.name ∉ borrowed ++ produced)
    match decl.value with
    | .lit (.nat _) => fresh && checkSourceCode borrowed (decl.fvarId.name :: produced) tail
    | .fap name args =>
      match args.toList with
      | [.fvar left, .fvar right] =>
        decide (name = ``Nat.add) &&
          decide (left.name ∈ borrowed ++ produced) &&
          decide (right.name ∈ borrowed ++ produced) && fresh &&
          checkSourceCode borrowed (decl.fvarId.name :: produced) tail
      | _ => false
    | _ => false
  | _ => false

/-- Every accepted body has an owned return, with all operand reads in scope. -/
theorem checkSourceCode_sound (borrowed produced : Scope) (code : LCNF.Code .impure)
    (accepted : checkSourceCode borrowed produced code = true) :
    SourceCode borrowed produced code := by
  fun_induction checkSourceCode borrowed produced code
  case case1 => exact .ret (of_decide_eq_true accepted)
  case case2 produced decl tail natural value ih =>
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨isFresh, next⟩ := accepted
    exact .literal value (of_decide_eq_true isFresh) (ih next)
  case case3 produced decl tail name args value left right arguments ih =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    obtain ⟨⟨⟨⟨callee, leftScoped⟩, rightScoped⟩, isFresh⟩, next⟩ := accepted
    have exactArgs : args = #[.fvar left, .fvar right] := by
      simpa using congrArg List.toArray arguments
    apply SourceCode.add (left := left) (right := right)
    · simpa [callee, exactArgs] using value
    · exact leftScoped
    · exact rightScoped
    · exact of_decide_eq_true isFresh
    · exact ih next
  all_goals cases accepted

/-- The structural checker is complete for the independent source rules. -/
theorem checkSourceCode_complete {borrowed produced : Scope} {code : LCNF.Code .impure}
    (valid : SourceCode borrowed produced code) :
    checkSourceCode borrowed produced code = true := by
  induction valid with
  | ret owned => simp [checkSourceCode, owned]
  | literal value fresh next ih => simp [checkSourceCode, value, fresh, ih]
  | add value leftScoped rightScoped fresh next ih =>
    simp [checkSourceCode, value, leftScoped, rightScoped, fresh, ih]

/-- Kernel-checked reflection supplies a decidable producer-side membership test. -/
theorem checkSourceCode_iff (borrowed produced : Scope) (code : LCNF.Code .impure) :
    checkSourceCode borrowed produced code = true ↔ SourceCode borrowed produced code :=
  ⟨checkSourceCode_sound borrowed produced code, checkSourceCode_complete⟩

instance (borrowed produced : Scope) (code : LCNF.Code .impure) :
    Decidable (SourceCode borrowed produced code) :=
  decidable_of_iff (checkSourceCode borrowed produced code = true)
    (checkSourceCode_iff borrowed produced code)

/-- A return with no locally produced names is rejected even when its name is
in the borrowed scope. Thus scope membership does not imply transfer ownership. -/
theorem borrowedReturnRejected (borrowed : Scope) (result : FVarId) :
    ¬ SourceCode borrowed [] (.return result) := by
  intro valid
  cases valid with
  | ret owned => cases owned

/-- Two borrowed parameters and a locally owned Nat result. Semantic types
are fixed by SourceCode, independently of all stored Expr annotations. -/
def EntrySourceFragment (entry : LCNF.Decl .impure) : Prop :=
  match entry.params.toList, entry.value with
  | [left, right], .code body =>
    left.borrow = true ∧ right.borrow = true ∧
    right.fvarId.name ≠ left.fvarId.name ∧
    SourceCode [left.fvarId.name, right.fvarId.name] [] body
  | _, _ => False

/-- Exact finite source closure: one code entry and the fixed binary Nat.add
external. Duplicate external formal names are rejected even though the body
never reads those binders.
This grammar/ownership layer deliberately leaves annotation scoping to a
separate check; it is not full LCNF source validity or production hygiene. -/
def SourcePair (entry external : LCNF.Decl .impure) (entryName : Name) : Prop :=
  entry.name = entryName ∧ external.name = ``Nat.add ∧ entryName ≠ ``Nat.add ∧
  entry.safe = true ∧ external.safe = true ∧
  entry.recursive = false ∧ external.recursive = false ∧
  entry.levelParams = [] ∧ external.levelParams = [] ∧
  EntrySourceFragment entry ∧
  (match external.params.toList, external.value with
   | [left, right], .extern _ =>
     left.borrow = true ∧ right.borrow = true ∧ right.fvarId.name ≠ left.fvarId.name
   | _, _ => False)

/-- Declaration order is immaterial for the unique, nonrecursive pair. -/
def SourceProgram (program : Fir.LeanIR.ImpureProgram) (entryName : Name) : Prop :=
  match program.decls.toList with
  | [first, second] => SourcePair first second entryName ∨ SourcePair second first entryName
  | _ => False

instance (entry : LCNF.Decl .impure) : Decidable (EntrySourceFragment entry) := by
  unfold EntrySourceFragment
  split <;> infer_instance

instance (entry external : LCNF.Decl .impure) (entryName : Name) :
    Decidable (SourcePair entry external entryName) := by
  unfold SourcePair
  split <;> infer_instance

instance (program : Fir.LeanIR.ImpureProgram) (entryName : Name) :
    Decidable (SourceProgram program entryName) := by
  unfold SourceProgram
  split <;> infer_instance

/-- The finite sequence of locally produced names, read directly from LCNF. -/
def localNames : LCNF.Code .impure → Scope
  | .let decl tail => decl.fvarId.name :: localNames tail
  | _ => []

/-- The terminal return in the straight-line syntax, without executing it. -/
def returnName? : LCNF.Code .impure → Option Name
  | .let _ tail => returnName? tail
  | .return result => some result.name
  | _ => none

/-- Reflection has a concrete scoped-ownership consequence: the terminal
return selects an existing produced name or one of this body's fresh lets. -/
theorem SourceCode.ownedReturn {borrowed produced : Scope} {code : LCNF.Code .impure}
    (valid : SourceCode borrowed produced code) :
    ∃ result, returnName? code = some result ∧ result ∈ produced ++ localNames code := by
  induction valid with
  | ret owned => exact ⟨_, rfl, by simpa [localNames] using owned⟩
  | literal value fresh next ih =>
    obtain ⟨result, returns, member⟩ := ih
    exact ⟨result, returns, by simpa [localNames, List.mem_append, List.mem_cons,
      or_assoc, or_left_comm, or_comm] using member⟩
  | add value leftScoped rightScoped fresh next ih =>
    obtain ⟨result, returns, member⟩ := ih
    exact ⟨result, returns, by simpa [localNames, List.mem_append, List.mem_cons,
      or_assoc, or_left_comm, or_comm] using member⟩

/-- Every locally produced name is fresh for the complete initial scope. -/
theorem SourceCode.localNamesFresh {borrowed produced : Scope} {code : LCNF.Code .impure}
    (valid : SourceCode borrowed produced code) :
    ∀ name ∈ localNames code, name ∉ borrowed ++ produced := by
  induction valid with
  | ret owned => simp [localNames]
  | literal value fresh next ih =>
    intro name member initial
    simp only [localNames, List.mem_cons] at member
    rcases member with rfl | member
    · exact fresh initial
    · apply ih name member
      simp only [List.mem_append, List.mem_cons] at initial ⊢
      rcases initial with left | right
      · exact Or.inl left
      · exact Or.inr (Or.inr right)
  | add value leftScoped rightScoped fresh next ih =>
    intro name member initial
    simp only [localNames, List.mem_cons] at member
    rcases member with rfl | member
    · exact fresh initial
    · apply ih name member
      simp only [List.mem_append, List.mem_cons] at initial ⊢
      rcases initial with left | right
      · exact Or.inl left
      · exact Or.inr (Or.inr right)

/-- Fresh introduction in every rule gives a finite duplicate-free local scope. -/
theorem SourceCode.localNamesUnique {borrowed produced : Scope} {code : LCNF.Code .impure}
    (valid : SourceCode borrowed produced code) : (localNames code).Nodup := by
  induction valid with
  | ret owned => exact List.nodup_nil
  | literal value fresh next ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro member
    exact next.localNamesFresh _ member (by simp)
  | add value leftScoped rightScoped fresh next ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro member
    exact next.localNamesFresh _ member (by simp)

/-- Starting with borrowed inputs only, the accepted return is a fresh local
and cannot return a borrowed name, even if operand reads are repeated. -/
theorem SourceCode.returnIsLocal {borrowed : Scope} {code : LCNF.Code .impure}
    (valid : SourceCode borrowed [] code) :
    ∃ result, returnName? code = some result ∧
      result ∈ localNames code ∧ result ∉ borrowed := by
  obtain ⟨result, returns, member⟩ := valid.ownedReturn
  have localMember : result ∈ localNames code := by simpa using member
  exact ⟨result, returns, localMember, by simpa using valid.localNamesFresh result localMember⟩

/-- Annotation-only profile on the actual code; it does not inspect literal
payloads, call symbols, ownership, compilation or support-check outcomes. -/
inductive CanonicalTObjectCode : LCNF.Code .impure → Prop where
  | ret (result : FVarId) : CanonicalTObjectCode (.return result)
  | letBind {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
      (annotation : decl.type = LCNF.ImpureType.tobject)
      (next : CanonicalTObjectCode tail) : CanonicalTObjectCode (.let decl tail)

/-- A public annotation/import profile, independent of the production guard.
The separate source predicate assigns the two semantic Nat signatures. -/
def CanonicalTObjectPair (entry external : LCNF.Decl .impure) : Prop :=
  entry.type = LCNF.ImpureType.tobject ∧ external.type = LCNF.ImpureType.tobject ∧
  (∀ parameter ∈ entry.params.toList, parameter.type = LCNF.ImpureType.tobject) ∧
  (∀ parameter ∈ external.params.toList, parameter.type = LCNF.ImpureType.tobject) ∧
  (match entry.value with | .code body => CanonicalTObjectCode body | _ => False) ∧
  external.value = .extern { entries := [.standard `all "lean_nat_add"] }

/-- The annotation/import profile permits either declaration order. -/
def CanonicalTObjectProgram (program : Fir.LeanIR.ImpureProgram) : Prop :=
  match program.decls.toList with
  | [first, second] => CanonicalTObjectPair first second ∨ CanonicalTObjectPair second first
  | _ => False

end FirBlueprint.Contracts.NatFragment
