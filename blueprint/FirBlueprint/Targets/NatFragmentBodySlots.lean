import FirBlueprint.Targets.NatFragmentBodyRun
import FirBlueprint.Targets.NatFragmentDomain

/-! Resolve the parameters in the real target locals supplied at entry.
This uses no opaque hypothesis about the source arguments. -/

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

theorem shape (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name) :
    spec.targetFunction.numParams = 2 ∧ name = entryName.toString := by
  obtain ⟨k, compat, low⟩ := p.lowered
  obtain ⟨other, body, ad, eq, _⟩ := p.adapted k compat
  rw [← show sym = p.symbolic k from Except.ok.inj (spec.lowered.symm.trans low)] at ad
  cases Except.ok.inj (spec.adapted.symm.trans ad)
  have mem := List.mem_of_getElem? spec.targetFunctionFound
  have found := spec.exported
  rw [eq] at mem found
  simp [EntryProfile.physicalModule] at mem
  rw [mem]
  refine ⟨rfl, ?_⟩
  simp [EntryProfile.physicalModule, Wasm.Module.findExport] at found
  exact found.1.symm

structure Slots (p : EntryProfile program entryName) (env : Env) (w : RefinementWitness)
    (x y : Wasm.Value) : Prop where
  first : ∀ v, lookup env p.left.fvarId = some v → SlotRel w x v
  second : ∀ v, lookup env p.right.fvarId = some v → SlotRel w y v

theorem slot {v : Value} (repr : PhysicalValueRel w .tobject x v) : SlotRel w x v := by
  cases repr with
  | word32 value => exact ⟨_, rfl, value⟩
  | word64 value | float32Bits value | float64Bits value => cases value

theorem slots (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (arity : parameters.length = spec.targetFunction.numParams)
    (rel : StateRelated fn rt env st (spec.targetFunction.toLocals parameters.reverse) w) :
    ∃ x y, parameters = [y,x] ∧ Slots p env w x y := by
  rw [(shape p spec).1] at arity
  obtain _ | ⟨y, _ | ⟨x, _ | ⟨z, zs⟩⟩⟩ := parameters <;> simp at arity
  have rows : functionBindings fn = p.bindings :=
    spec.localKindsExact.symm.trans (Source.uniqueRow p spec.toConcreteSupportedFunction).2
  refine ⟨x, y, rfl, ?_, ?_⟩
  · intro v read
    obtain ⟨physical, atSlot, repr⟩ := rel.resolve (kind := .tobject) (index := 0) read
      (by rw [rows]; simp [objectRows, FirTalos.findFVar?]) (by rw [rows]; rfl)
    change some x = some physical at atSlot
    exact slot (Option.some.inj atSlot ▸ repr)
  · intro v read
    obtain ⟨physical, atSlot, repr⟩ := rel.resolve (kind := .tobject) (index := 1) read
      (by rw [rows]; simp [objectRows, FirTalos.findFVar?, Ne.symm p.different]) (by rw [rows]; rfl)
    change some y = some physical at atSlot
    exact slot (Option.some.inj atSlot ▸ repr)

theorem Slots.prior (s : Slots p env w x y) (rel : ConcreteRuntimeRel st.host.runtime w rt) :
    Prior p rt env := by
  intro id member used v read
  have cast {l r : FVarId} (eq : l.name = r.name) : l = r := by
    cases l; cases r; cases eq; rfl
  simp at member
  rcases member with h | h <;> rw [cast h] at read
  · exact (s.first v read).earlier rel
  · exact (s.second v read).earlier rel

end Body

end FirBlueprint.Targets.NatFragment
