import FirBlueprint.Targets.NatFragmentProviderRun

/-! A single compiled export witnesses all immediate-input invocations,
including those that allocate on the target. -/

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


def Calls (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString) : Prop :=
  ∀ a b reserve, a ≤ maxImmediatePayload → b ≤ maxImmediatePayload →
    heapBase + reserve ≤ wordModulus →
    ∃ l r final value, LCNFEntryCondition spec addOnly [] reserve {}
      (inputs p (immediateNaturalValue a) (immediateNaturalValue b))
      (initialStore sym target.wasmModule handler) (witness sym) (stack l r) ∧
    EvaluatesFormula program entryName {} (immediateNaturalValue a) (immediateNaturalValue b)
      a b final value ∧
    (ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts addOnly →
      (formula program entryName).bytes a b = 0) ∧
    ((formula program entryName).bytes a b ≤ reserve →
      Decoded target hosts entryName (initialStore sym target.wasmModule handler) (stack l r)
        (ReturnedObservation final value) value ((formula program entryName).answer.atPair a b))

theorem compile (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ p : EntryProfile program entryName, ∃ sym target hosts ctx fn,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∃ spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString,
        spec.sourceDeclaration = p.entry ∧ spec.sourceResultKind = .tobject ∧
        ctx.cachedDeclarations = cachedDeclarationNames program ∧ Calls p spec := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨sym, target, hosts, lower, valid, adapt, resolve, _⟩ :=
    natFragmentCompilerPreservation source canonical
  have found : program.findDecl? p.entry.name = some p.entry := by rw [p.entryNamed]; exact p.findEntry
  have kind : abiKind? p.entry.type = .ok (some .tobject) := by
    rw [p.entryType]; exact abiKind?_tobject
  obtain ⟨rootCtx, _, root, caches, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lower).mp (p.wasmSupported source))
    lower adapt resolve found p.entryCode kind
  obtain ⟨ctx, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := rootCtx) root.contextProgram caches root.programNamesUnique
    lower adapt found p.entryCode kind
  let spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString := {
    row.toSupportedFunction root with
    exported := by
      conv => lhs; rw [← p.entryNamed]
      exact row.canonicalExport root.programNamesUnique lower adapt }
  refine ⟨p, sym, target, hosts, ctx, fn, lower, valid, adapt, resolve, spec, rfl,
    (p.generated lower row).1, row.contextCaches, ?_⟩
  intro a b reserve ha hb space
  obtain ⟨l, _, first, left⟩ := immediateNaturalInput .initial {} (witness sym) a ha
  obtain ⟨r, _, second, right⟩ := immediateNaturalInput .initial {} (witness sym) b hb
  have entry : LCNFEntryCondition spec addOnly [] reserve {}
      (inputs p (immediateNaturalValue a) (immediateNaturalValue b))
      (initialStore sym target.wasmModule handler) (witness sym) (stack l r) :=
    entryFrame p row lower adapt first second space
  obtain ⟨final, value, eval, free, paid⟩ := invoke source canonical p spec
    row.contextCaches entry (by intro i cell h; cases h) left right
  exact ⟨l, r, final, value, entry, eval, free, paid⟩

end Provider

end FirBlueprint.Targets.NatFragment
