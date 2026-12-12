import FirBlueprint.Targets.NatFragmentDecode
import FirBlueprint.Targets.NatFragmentProviderRun

/-! Recover the named arguments from a body environment. An absent
parameter is represented by an erased value, which the decoder
rejects exactly when that slot is read. -/

open FirBlueprint.Targets.UnifiedFragment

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


namespace Body

variable {p : EntryProfile program entryName} {id : FVarId} {u v : Value} {a b fuel : Nat}

def argument (env : Env) (id : FVarId) : Value :=
  (lookup env id).getD .erased

abbrev left (p : EntryProfile program entryName) (env : Env) := argument env p.left.fvarId
abbrev right (p : EntryProfile program entryName) (env : Env) := argument env p.right.fvarId

def ReadsBound (p : EntryProfile program entryName) (env : Env) : Prop :=
  ∀ id : FVarId, id.name ∈ [p.left.fvarId.name, p.right.fvarId.name] → id.name ∈ reads p.code →
    lookup env id = some (argument env id)

theorem mustLookup (p : EntryProfile program entryName) (valid : SourceCode borrowed produced code)
    (ok : Returns obs (bodyState program rt env code)) (member : id.name ∈ borrowed)
    (used : id.name ∈ reads code) : ∃ v, lookup env id = some v := by
  induction valid generalizing env rt with
  | @ret produced result owned =>
    have eq : id = result := by
      cases id; cases result; simp [reads] at used; cases used; rfl
    subst result
    cases read : lookup env id with
    | some v => exact ⟨_, rfl⟩
    | none => exact False.elim (ok.noFault (other := bodyState program rt env (.return id))
        (fault := .unknownVar id) (by simp [bodyState, executeStep, coreStep, lookupValue, read, fail]))
  | @literal produced decl tail n op fresh next ih =>
    have diff : decl.fvarId.name ≠ id.name :=
      fun h => fresh (List.mem_append_left _ (h.symm ▸ member))
    obtain ⟨v, read⟩ := ih (ok.next (literalBodyStep op)) (by simpa [reads, op] using used)
    exact ⟨v, by simpa [Fir.LeanIR.Impure.bind, lookup, diff] using read⟩
  | @add produced decl tail x y op _ _ fresh next ih =>
    obtain ⟨l, r, _, _, _, _, args, _, _, stage, _, call, _, restore⟩ := p.replayAdd op ok
    simp [reads, op] at used
    rcases used with h | h | later
    · have eq : id = x := by cases id; cases x; cases h; rfl
      exact ⟨l, eq.symm ▸ (pair_lookup args).1⟩
    · have eq : id = y := by cases id; cases y; cases h; rfl
      exact ⟨r, eq.symm ▸ (pair_lookup args).2⟩
    · have diff : decl.fvarId.name ≠ id.name :=
        fun h => fresh (List.mem_append_left _ (h.symm ▸ member))
      obtain ⟨v, read⟩ := ih (((ok.next stage).next call).next restore) later
      exact ⟨v, by simpa [Fir.LeanIR.Impure.bind, lookup, diff] using read⟩

theorem boundOfReturn (p : EntryProfile program entryName)
    (ok : Returns obs (bodyState program rt env p.code)) : ReadsBound p env := by
  intro id param used
  obtain ⟨v, read⟩ := mustLookup p p.sourceCode ok param used
  simp [argument, read]

theorem argBound (arg : NatArgument rt (argument env id) a) :
    lookup env id = some (argument env id) := by
  unfold argument at *
  cases read : lookup env id with
  | none => rw [read] at arg; cases arg
  | some v => rfl

private theorem sameId {x y : FVarId} (h : x.name = y.name) : x = y := by
  cases x; cases y; cases h; rfl

theorem boundOfDecode (got : decode? program entryName rt (left p env) (right p env) = some (a,b)) :
    ReadsBound p env := by
  intro id param used
  obtain ⟨first, second⟩ := p.decode_iff.mp got
  simp at param
  rcases param with eq | eq
  · have same : id = p.left.fvarId := sameId eq
    subst id
    exact argBound (by simpa [select, used] using first)
  · have same : id = p.right.fvarId := sameId eq
    subst id
    exact argBound (by simpa [select, used] using second)

theorem ReadsBound.agree (bound : ReadsBound p env) :
    AgreesOn [p.left.fvarId.name, p.right.fvarId.name] [] p.code env
      (Provider.inputs p (left p env) (right p env)) := by
  intro id member used
  rw [bound id (by simpa using member) used]
  simp at member
  rcases member with h | h <;> rw [sameId h] <;>
    simp [Provider.inputs, Fir.LeanIR.Impure.bind, left, right, lookup, p.different]

end Body

end FirBlueprint.Targets.NatFragment
