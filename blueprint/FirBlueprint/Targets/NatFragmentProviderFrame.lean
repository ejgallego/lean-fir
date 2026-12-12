import FirBlueprint.Targets.NatFragmentUniversal
import FirBlueprint.Targets.NatFragmentBudget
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

end Provider

end FirBlueprint.Targets.NatFragment
