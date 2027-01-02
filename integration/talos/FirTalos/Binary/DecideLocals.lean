module

public import FirTalos.Adapter
public import FirTalos.Binary.DecideNames

/-!
# Finding locals by evaluation

Lean hides the comparison of names, so a module cannot evaluate `findFVar?`.
-/

public section

namespace FirTalos.Binary.DecideNames

/-- `findFVar?` with a comparison of names that `decide` can evaluate. -/
@[expose] def position (id : Lean.FVarId) : List (Lean.FVarId × Fir.Wasm.AbiKind) → Option Nat
  | [] => none
  | (candidate, _) :: rest =>
      if nameEq candidate.name id.name then some 0 else (position id rest).map (· + 1)

theorem findFVar?_eq (locals : List (Lean.FVarId × Fir.Wasm.AbiKind)) (id : Lean.FVarId) :
    FirTalos.findFVar? locals id = position id locals := by
  induction locals with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨candidate, kind⟩ := first
    rw [FirTalos.findFVar?, position, ih, name_beq_eq]
    try rfl

/-- Decides the position of a local in a closed list of locals. -/
macro "decide_locals" : tactic => `(tactic| first
  | (simp only [FirTalos.findFVar?, name_beq_eq, List.cons_append, List.nil_append]; decide)
  | (simp only [findFVar?_eq]; decide +kernel))

/-- The first local of a list has position zero. -/
theorem findFVar?_head (first : Lean.FVarId × Fir.Wasm.AbiKind)
    (rest : List (Lean.FVarId × Fir.Wasm.AbiKind)) :
    FirTalos.findFVar? (first :: rest) first.1 = some 0 := by
  simp [FirTalos.findFVar?]

/-- `findLabel?` with a comparison of names that `decide` can evaluate. -/
@[expose] def labelPosition (id : Lean.FVarId) : FirTalos.LabelContext → Option Nat
  | [] => none
  | none :: rest => (labelPosition id rest).map (· + 1)
  | some candidate :: rest =>
      if nameEq candidate.name id.name then some 0 else (labelPosition id rest).map (· + 1)

theorem findLabel?_eq (labels : FirTalos.LabelContext) (id : Lean.FVarId) :
    FirTalos.findLabel? labels id = labelPosition id labels := by
  induction labels with
  | nil => rfl
  | cons first rest ih =>
    cases first <;> simp only [FirTalos.findLabel?, labelPosition, ih, name_beq_eq]

/-- The value that a list of pairs gives a name, with the same comparison. -/
@[expose] def lookupName (name : Lean.Name) : List (Lean.Name × Nat) → Option Nat
  | [] => none
  | (candidate, value) :: rest =>
      if nameEq candidate name then some value else lookupName name rest

-- `simp` evaluates these searches on closed lists.
attribute [simp] nameEq position labelPosition lookupName

theorem mem_of_lookupName {name : Lean.Name} {value : Nat} :
    ∀ {pairs : List (Lean.Name × Nat)}, lookupName name pairs = some value → (name, value) ∈ pairs
  | (candidate, other) :: rest, found => by
    rw [lookupName] at found
    split at found
    · next same => cases found; rw [nameEq_iff.mp same]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookupName found)

end FirTalos.Binary.DecideNames
