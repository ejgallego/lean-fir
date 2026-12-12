import FirBlueprint.Targets.NatFragmentResult
import FirBlueprint.Targets.NatAddCapture

/-! Source shapes and let suffixes. No annotation, external metadata,
backend check, compilation result or returned execution is required. -/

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


namespace Source

structure Shape (program : Fir.LeanIR.ImpureProgram) (entryName : Name) where
  entry : LCNF.Decl .impure
  external : LCNF.Decl .impure
  left : LCNF.Param .impure
  right : LCNF.Param .impure
  x : LCNF.Param .impure
  y : LCNF.Param .impure
  body : LCNF.Code .impure
  entryFound : program.findDecl? entryName = some entry
  externalFound : program.findDecl? ``Nat.add = some external
  params : entry.params = #[left, right]
  formals : external.params = #[x, y]
  code : entry.value = .code body
  primitive : ∃ metadata, external.value = .extern metadata
  distinct : right.fvarId.name ≠ left.fvarId.name
  different : y.fvarId.name ≠ x.fvarId.name
  valid : SourceCode [left.fvarId.name, right.fvarId.name] [] body

private theorem fromPair {first second}
    (order : program.decls = #[first, second] ∨ program.decls = #[second, first])
    (pair : SourcePair first second entryName) : Nonempty (Shape program entryName) := by
  obtain ⟨entry, external, different, _, _, _, _, _, _, checked, handler⟩ := pair
  unfold EntrySourceFragment at checked
  split at checked
  next l r body params code =>
    split at handler
    next x y metadata formals primitive =>
      refine ⟨⟨first, second, l, r, x, y, body, ?_, ?_, ?_, ?_, code,
        ⟨_, primitive⟩, checked.2.2.1, handler.2.2, checked.2.2.2⟩⟩
      · rcases order with eq | eq <;>
          simp [Fir.LeanIR.Program.findDecl?, eq, entry, external, Ne.symm different]
      · rcases order with eq | eq <;>
          simp [Fir.LeanIR.Program.findDecl?, eq, entry, external, different]
      · simpa using congrArg List.toArray params
      · simpa using congrArg List.toArray formals
    next => contradiction
  next => contradiction

theorem shape (source : SourceProgram program entryName) : Nonempty (Shape program entryName) := by
  unfold SourceProgram at source
  split at source
  next first second eq =>
    have order : program.decls = #[first, second] := by simpa using congrArg List.toArray eq
    exact source.elim (fromPair (.inl order)) (fromPair (.inr order))
  next => contradiction

def ofProfile (p : EntryProfile program entryName) : Shape program entryName :=
  ⟨p.entry, p.external, p.left, p.right, p.externalLeft, p.externalRight, p.code,
    p.findEntry, p.findExternal, p.entryParams, p.externalParams, p.entryCode, ⟨_, p.externalValue⟩,
    p.different, p.externalDifferent, p.sourceCode⟩

abbrev Shape.paramsScope (q : Shape program entryName) :=
  [q.left.fvarId.name, q.right.fvarId.name]

inductive Position (q : Shape program entryName) :
    FirBlueprint.Contracts.NatFragment.Scope → LCNF.Code .impure → Prop where
  | start : Position q [] q.body
  | tail {produced decl body} (atLet : Position q produced (.let decl body)) :
      Position q (decl.fvarId.name :: produced) body

variable {q : Shape program entryName}

theorem Position.checked (pos : Position q produced code) :
    SourceCode q.paramsScope produced code := by
  induction pos with
  | start => exact q.valid
  | tail _ ih =>
    cases ih with
    | literal _ _ next | add _ _ _ _ next => exact next

def ProvidesAdd (impl : ExternalImpl) : Prop :=
  ∀ {req rt a b}, NatAddInputs req rt a b →
    impl.call req rt = .ok (semanticNaturalExternalResponse rt (a + b))

theorem provides : ProvidesAdd validationExternals :=
  fun h => (validation_natAdd h).1

end Source

end FirBlueprint.Targets.NatFragment
