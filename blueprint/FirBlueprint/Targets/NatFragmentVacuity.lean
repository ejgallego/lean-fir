import FirBlueprint.Targets.NatFragmentUniform

/-! For canonical addition modules, the uniform address premise and
the existence of any handler implementing the frame laws are mutually
exclusive. This includes the full validation dispatcher. -/

open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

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


namespace Provider

variable {reserve a b : Nat} {u v : Value} {l r : Word32} {hosts : ResolvedHosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {parameters : List Wasm.Value}


def Refines (table : ConcreteExternalImpl) (impl : ExternalImpl) : Prop :=
  table.IntegerResultRefines impl ∧
  FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines table impl ∧
  FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines table impl

variable {impl : ExternalImpl} {table : ConcreteExternalImpl}
  {name : String} {facts : ReuseCapacityFacts}

theorem installed (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters) :
    Refines st.host.externals impl := entry.2.1.1.1.2

theorem install (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (entry : LCNFEntryCondition spec addOnly [] reserve {} env
      (initialStore sym target.wasmModule handler) (witness sym) parameters)
    (laws : Refines table impl) :
    LCNFEntryCondition spec impl [] reserve {} env
      (initialStore sym target.wasmModule table) (witness sym) parameters := by
  obtain ⟨arity, ⟨⟨⟨base, _⟩, _⟩, _⟩, abi⟩ := entry
  refine ⟨arity, ConcreteReuseCapacityCacheFrame.adaptedInitial ?_ (cacheFacts p spec.lowered)
    spec.adapted ⟨rfl, rfl⟩, abi⟩
  exact ⟨⟨base, laws⟩, rfl⟩

theorem safety_iff (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (provider : Source.ProvidesAdd impl) :
    ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl ↔
      ¬ ∃ table, Refines table impl := by
  constructor
  · rintro law ⟨table, laws⟩
    obtain ⟨p, _, _, _, _, _, low, _, ad, res, spec, _, _, _, calls⟩ := compile source canonical
    cases Except.ok.inj (lower.symm.trans low)
    cases Except.ok.inj (adapt.symm.trans ad)
    cases Except.ok.inj (resolve.symm.trans res)
    obtain ⟨l, r, _, _, entry, _⟩ := calls 2147483647 1 0 (by decide) (by decide) (by decide)
    obtain ⟨_, _, _, left⟩ := immediateNaturalInput .initial {} (witness sym) 2147483647 (by decide)
    obtain ⟨_, _, _, right⟩ := immediateNaturalInput .initial {} (witness sym) 1 (by decide)
    exact excludes provider p spec (install p spec entry laws) left right (by decide) law
  · intro missing
    apply AddressSpace.safety_iff.mpr
    intro ctx fn labels er es ew result caller facts rt env body st ls tape w before state after need
      core _ _
    exact False.elim (missing ⟨st.host.externals, core.resources.current.1.1.1.1.2⟩)

theorem incompatible (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (provider : Source.ProvidesAdd impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters) :
    ¬ ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl :=
  fun law => (safety_iff source canonical spec.lowered spec.adapted spec.hostsResolved provider).mp
    law ⟨_, installed spec entry⟩

theorem noUniform (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts) :
    ¬ ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts addOnly :=
  fun law => (safety_iff source canonical lower adapt resolve addition).mp law
    ⟨handler, integer, natural, scalar⟩

/-- The uniform premise rules out even a single validated entry,
before a source run or an external specification is requested. -/
theorem validation (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (law : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts
      validationExternals) :
    ¬ LCNFEntryCondition spec validationExternals facts reserve rt env st w parameters :=
  fun entry => incompatible source canonical spec Source.provides entry law

end Provider

end FirBlueprint.Targets.NatFragment
