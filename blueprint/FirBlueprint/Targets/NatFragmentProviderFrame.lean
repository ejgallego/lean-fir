import FirBlueprint.Targets.NatFragmentUniversal
import FirBlueprint.Targets.NatFragmentSpine
import FirBlueprint.Targets.NatAddImmediateEntry
import FirBlueprint.Targets.NatFragmentResult

/-! A generated declaration supplies the local frame. Initial memory,
empty caches and the checked handler supply the rest of the entry. -/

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

variable {reserve : Nat} {u v : Value} {l r : Word32}

abbrev inputs (p : EntryProfile program entryName) (u v : Value) :=
  bind (bind [] p.left.fvarId u) p.right.fvarId v

abbrev witness (sym : Fir.Wasm.Module) :=
  initialWitness (closureDispatch sym) (closureDescriptors sym)

abbrev stack (l r : Word32) := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]

theorem cacheFacts (p : EntryProfile program entryName) (lower : lowerSupported program = .ok sym) :
    LazyCacheValidationFacts sym := by
  obtain ⟨_, _, h⟩ := p.lowered
  cases Except.ok.inj (lower.symm.trans h)
  constructor
  · rfl
  · intro _ h
    simp [symbolicModule] at h

theorem entryFrame (p : EntryProfile program entryName)
    (row : ConcreteGeneratedInternalDeclaration program p.entry ctx p.code sym fn target)
    (lower : lowerSupported program = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target)
    (first : ValueRel (witness sym) .tobject (.word32 l) u)
    (second : ValueRel (witness sym) .tobject (.word32 r) v)
    (space : heapBase + reserve ≤ wordModulus) :
    (stack l r).length = row.targetFunction.numParams ∧
    ConcreteReuseCapacityCacheAbiFrame ctx sym fn addOnly [] reserve {} (inputs p u v)
      (initialStore sym target.wasmModule handler)
      (row.targetFunction.toLocals (stack l r).reverse) (witness sym) := by
  have known : declarationParameterKinds? program p.entry = some #[.tobject, .tobject] := by
    simp [declarationParameterKinds?, p.entryParams, declarationParamKind?, p.leftType,
      p.rightType, abiKind?_tobject, p.entryRetained]
  have bound : bindParams p.entry.params #[u,v] = .ok (inputs p u v) := by
    simp [bindParams, p.entryParams, inputs]
  have repr : ConstructorArgumentsRelated (witness sym) [.tobject, .tobject]
      (stack l r).reverse [u,v] := .cons (.word32 first) (.cons (.word32 second) .nil)
  obtain ⟨entry, count⟩ := generatedEntryFrame row known bound repr
  refine ⟨count.symm, ConcreteReuseCapacityCacheFrame.adaptedInitial ?_ (cacheFacts p lower)
    adapted ⟨rfl, rfl⟩, ClosureAllocationsAbiAligned.initial _ _ _⟩
  have rel : StateRelated fn {} (inputs p u v) (initialStore sym target.wasmModule handler)
      (row.targetFunction.toLocals (stack l r).reverse) (witness sym) :=
    ⟨ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym), rfl, entry.related⟩
  refine ⟨⟨⟨rel.withEmptyReuseCapacity, ?_, ?_, ?_⟩, integer, natural, scalar⟩, rfl⟩
  · intro _ _ _ _ h
    cases h
  · obtain ⟨params, locals, _⟩ := function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, params] at count
    simp [ConcreteLocalFrameAligned, Wasm.Function.toLocals, locals, count]
  · exact ⟨show 0 < heapBase by decide, space⟩

/-- Generated internal declaration and supported export for a canonical Nat
entry, independent of body evaluation or paid traversal. -/
structure Generated (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (p : EntryProfile program entryName)
    (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) where
  ctx : Fir.Wasm.Context
  fn : Fir.Wasm.Function
  row : ConcreteGeneratedInternalDeclaration program p.entry ctx p.code sym fn target
  spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString
  sourceDecl : spec.sourceDeclaration = p.entry
  targetFn : spec.targetFunction = row.targetFunction
  resultKind : spec.sourceResultKind = .tobject
  caches : ctx.cachedDeclarations = cachedDeclarationNames program

theorem Generated.exists {hosts : ResolvedHosts}
    (source : SourceProgram program entryName)
    (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts) :
    Nonempty (Generated program entryName p sym target hosts) := by
  have found : program.findDecl? p.entry.name = some p.entry := by
    rw [p.entryNamed]; exact p.findEntry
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
  exact ⟨⟨ctx, fn, row, spec, rfl, rfl, (p.generated lower row).1, row.contextCaches⟩⟩

theorem Generated.immediateEntry {hosts : ResolvedHosts} {p : EntryProfile program entryName}
    (g : Generated program entryName p sym target hosts)
    (a b reserve : Nat) (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload)
    (space : heapBase + reserve ≤ wordModulus) :
    ∃ l r,
      LCNFEntryCondition g.spec addOnly [] reserve {}
        (inputs p (immediateNaturalValue a) (immediateNaturalValue b))
        (initialStore sym target.wasmModule handler) (witness sym) (stack l r) ∧
      NatArgument {} (immediateNaturalValue a) a ∧
      NatArgument {} (immediateNaturalValue b) b := by
  obtain ⟨l, _, first, left⟩ := immediateNaturalInput .initial {} (witness sym) a ha
  obtain ⟨r, _, second, right⟩ := immediateNaturalInput .initial {} (witness sym) b hb
  refine ⟨l, r, ?_, left, right⟩
  unfold LCNFEntryCondition
  rw [g.targetFn]
  exact entryFrame p g.row g.spec.lowered g.spec.adapted first second space

theorem Generated.ofProgram (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ p : EntryProfile program entryName, ∃ sym target hosts,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      Nonempty (Generated program entryName p sym target hosts) := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨k, compat, lower⟩ := p.lowered
  obtain ⟨target, _, adapt, _, _⟩ := p.adapted k compat
  obtain ⟨hosts, resolve⟩ := p.resolved k compat
  exact ⟨p, _, target, hosts, lower, p.validated k compat, adapt, resolve,
    Generated.exists source p lower adapt resolve⟩

end Provider

end FirBlueprint.Targets.NatFragment
