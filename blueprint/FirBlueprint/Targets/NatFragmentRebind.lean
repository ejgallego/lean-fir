import FirBlueprint.Targets.NatFragmentBodySlots

/-! The entry relation requires representation of present bindings.
With no outstanding reuse tokens we can rebind the same row on any
subset of its two parameters. -/

open FirBlueprint.Contracts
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
  {hosts : ResolvedHosts} {st : Wasm.Store Host} {w : RefinementWitness} {name : String}
  {x y : Wasm.Value} {parameters : List Wasm.Value} {impl : ExternalImpl}
  {facts : ReuseCapacityFacts} {reserve : Nat}

def ParametersOnly (p : EntryProfile program entryName) (env : Env) : Prop :=
  ∀ ⦃id value⦄, lookup env id = some value → id = p.left.fvarId ∨ id = p.right.fvarId

theorem rebind {original : Env} (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (entry : LCNFEntryCondition spec impl [] reserve rt original st w parameters)
    (only : ParametersOnly p env) :
    LCNFEntryCondition spec impl [] reserve rt env st w [y,x] ↔ Slots p env w x y := by
  constructor
  · intro changed
    obtain ⟨_, _, eq, matched⟩ :=
      slots p spec changed.1 changed.2.cacheFrame.stateRelated.stateRelated
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact matched
  intro matched
  have rows : functionBindings fn = p.bindings :=
    spec.localKindsExact.symm.trans (Source.uniqueRow p spec.toConcreteSupportedFunction).2
  obtain ⟨count, ⟨⟨⟨⟨state, _, frame, budget⟩, laws⟩, desc⟩, caches⟩, aligned⟩ := entry
  have related : StateRelated fn rt env st (spec.targetFunction.toLocals [x,y]) w := by
    refine ⟨state.1.1, state.1.2.1, ?_⟩
    intro id value read
    rw [rows]
    rcases only read with rfl | rfl
    · obtain ⟨word, rfl, repr⟩ := matched.first _ read
      exact ⟨0, .tobject, _, by simp [objectRows, FirTalos.findFVar?], rfl, rfl, .word32 repr⟩
    · obtain ⟨word, rfl, repr⟩ := matched.second _ read
      exact ⟨1, .tobject, _, by simp [objectRows, FirTalos.findFVar?, Ne.symm p.different],
        rfl, rfl, .word32 repr⟩
  have size := (shape p spec).1
  refine ⟨size.symm, ⟨⟨⟨⟨related.withEmptyReuseCapacity, ?_, ?_, budget⟩, laws⟩, desc⟩,
    caches⟩, aligned⟩
  · intro _ _ _ _ h
    cases h
  · simpa [ConcreteLocalFrameAligned, Wasm.Function.toLocals, count, size] using frame

end Body

end FirBlueprint.Targets.NatFragment
