import FirBlueprint.Targets.NatFragmentBodyConverse
import FirBlueprint.Targets.NatFragmentProviderEntry

/-! Initial frames with arbitrarily little remaining address space.
The empty live heap permits an already consumed prefix. -/

open FirBlueprint.Contracts FirBlueprint.Targets.SourceSafety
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

def AtCursor (cursor : Nat) : Prop :=
  heapBase ≤ cursor ∧ cursor % 8 = 0 ∧ cursor ≤ wordModulus

noncomputable def consumed (cursor : Nat) : MemoryState :=
  { memory := Array.replicate cursor 0, heapCursor := cursor }

theorem emptyAt (sym : Fir.Wasm.Module) {cursor : Nat} (valid : AtCursor cursor) :
    LiveHeapRel (consumed cursor) (Provider.witness sym) {} ∧
      (consumed cursor).AddressSpaceBudget 0 := by
  refine ⟨{
    frontier := ⟨valid.2.1, by simp [consumed], ?_⟩
    frontierBase := valid.1
    witnessWellFormed := initialWitness_wellFormed _ _
    locationsBeforeNext := by intro _ _ h; cases h
    releaseFuelBound := ?_
    descriptorsOwned := by intro _ _ h; cases h
    descriptorRegion := by intro _ _ h; cases h
    descriptorDisjoint := by intro _ _ _ _ h; cases h
    semanticToConcrete := by intro _ _ h; cases h
    concreteToSemantic := by intro _ _ h; cases h
    promoted := by intro _ _ h; cases h },
    Nat.lt_of_lt_of_le (show 0 < heapBase by decide) valid.1, valid.2.2⟩
  · intro address start stop
    simp [consumed] at start stop
    omega
  · simp [consumed, headerBytes]

noncomputable def shifted (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (cursor : Nat) : Wasm.Store Host :=
  replaceHeap (initialStore sym target.wasmModule Provider.handler) (consumed cursor)

theorem shift (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (entry : LCNFEntryCondition spec impl [] reserve {} env
      (initialStore sym target.wasmModule Provider.handler) (Provider.witness sym) parameters)
    {cursor : Nat} (valid : AtCursor cursor) :
    LCNFEntryCondition spec impl [] 0 {} env (shifted sym target cursor)
      (Provider.witness sym) parameters := by
  obtain ⟨empty, space⟩ := emptyAt sym valid
  obtain ⟨count, ⟨⟨⟨⟨state, _, frame, _⟩, laws⟩, desc⟩, caches⟩, aligned⟩ := entry
  have rel : StateRelated fn {} env (shifted sym target cursor)
      (spec.targetFunction.toLocals parameters.reverse) (Provider.witness sym) :=
    ⟨ConcreteRuntimeRel.initial empty rfl rfl rfl (cacheDeclarations sym), rfl, state.1.2.2⟩
  refine ⟨count, ⟨⟨⟨⟨rel.withEmptyReuseCapacity, ?_, frame, space⟩, laws⟩, desc⟩,
    ?_⟩, aligned⟩
  · intro _ _ _ _ h
    cases h
  · have noInit : sym.initializers = #[] := by
      obtain ⟨_, _, h⟩ := p.lowered
      rw [Except.ok.inj (spec.lowered.symm.trans h)]
      rfl
    refine ⟨LazyCacheGlobalsRel.empty caches.1.checked rfl caches.1.hostLayout ?_ ?_, ⟨rfl,rfl⟩⟩ <;> simp [noInit]

end Body

end FirBlueprint.Targets.NatFragment
