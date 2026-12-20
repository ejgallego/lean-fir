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
  obtain ⟨p, sym, target, hosts, lower, valid, adapt, resolve, ⟨g⟩⟩ :=
    Generated.ofProgram source canonical
  refine ⟨p, sym, target, hosts, g.ctx, g.fn, lower, valid, adapt, resolve, g.spec,
    g.sourceDecl, g.resultKind, g.caches, ?_⟩
  intro a b reserve ha hb space
  obtain ⟨l, r, entry, left, right⟩ := g.immediateEntry a b reserve ha hb space
  obtain ⟨final, value, eval, paid⟩ := invoke source canonical p g.spec
    g.caches entry (by intro i cell h; cases h) left right
  exact ⟨l, r, final, value, entry, eval, paid⟩

end Provider

end FirBlueprint.Targets.NatFragment
